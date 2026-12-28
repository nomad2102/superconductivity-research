"""Extract plotted numbers from the public manuscript, no raster interpolation."""
import csv
import hashlib
import io
from pathlib import Path
import urllib.request

import pdfplumber

HERE = Path(__file__).resolve().parent
URL = "https://arxiv.org/pdf/1108.2800"
HASH = "5fb516d4deff7dde10c89966bc36e598669b324cd615bb9547bb5c8698d0c5c3"

if __name__ == "__main__":
    with urllib.request.urlopen(URL,timeout=40) as response:
        pdf = response.read()
    assert hashlib.sha256(pdf).hexdigest() == HASH
    with pdfplumber.open(io.BytesIO(pdf)) as doc:
        page = doc.pages[3]
        with (HERE/"fig1.csv").open("w",newline="") as fp:
            writer = csv.writer(fp,lineterminator="\n")
            writer.writerow(["path","color","x_pt","top_pt"])
            for i,p in enumerate(page.curves):
                rgb = p["stroking_color"]
                col = {(0.,.544922,0.):1,(0.,0.,1.):2,(1.,0.,0.):3}[rgb]
                for x,y in p["pts"]:
                    writer.writerow([i,col,round(x,4),round(y,4)])
        print([(i,len(p["pts"]),p["pts"][0],p["pts"][-1]) for i,p in enumerate(page.curves)])
        print([l["pts"] for l in page.lines if l["x0"]<104 and l["top"]<190])
