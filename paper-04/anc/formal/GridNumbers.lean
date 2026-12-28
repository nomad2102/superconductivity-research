import GridChecks

/- Integer endpoint witnesses for a row of Table 1. -/
namespace Gap.Grid.Row16C2
open Gap.Grid
elab "row_refl_16_2" : tactic => do
  (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.mkEqRefl (Lean.toExpr true))
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def vLow : Low 16 :=
  ⟨fun i => [1000000,286357,193735,109611,66835,42956,28809,20032,14370,10595,8001,6172,4853,3880,3149,2585].getD i.val 0,
   fun i => [1000000,342941,141590,76742,59689,48837,41324,35814,31601,28274,25582,23357,21489,19897,18525,17330].getD i.val 0,
   fun i => [6200449,2065278,1237279,881669,683440,589153,521978,463851,414345,371865,334691,301137,269399,237169,201107,157807].getD i.val 0,
   fun i => [159220,435797,628586,750091,825602,861587,886496,907158,923835,937290,948295,957525,965573,973007,980370,987775].getD i.val 0,
   fun i => [987244,900046,777740,661335,564252,507609,462734,420788,382789,348547,317388,288348,260126,230769,197161,155880].getD i.val 0,
   fun i => [2869616,927510,525882,348737,249635,209244,182183,158001,137157,119345,104066,90800,79053,68372,58348,48718].getD i.val 0,
   fun i => [329069,733180,885075,944228,970224,978801,983805,987745,990723,992952,994627,995901,996888,997669,998301,998814].getD i.val 0,
   fun i => [944307,680035,465447,329289,242204,204810,179234,156066,135886,118506,103509,90429,78809,68214,58250,48662].getD i.val 0,
   1802152⟩

private theorem vecLowOK : decide (lowVec vLow) = true := by row_refl_16_2
theorem vecLow : lowVec vLow := of_decide_eq_true vecLowOK

private theorem leftLowOK : decide (lowTest vLow 2 0) = true := by row_refl_16_2
theorem leftLow : lowTest vLow 2 0 := of_decide_eq_true leftLowOK

private theorem rightLowOK : decide (lowTest vLow 2 121) = true := by row_refl_16_2
theorem rightLow : lowTest vLow 2 121 := of_decide_eq_true rightLowOK

def vHigh : High 16 :=
  ⟨fun i => [1000000,513923,338377,206811,133962,90264,62801,44925,32940,24696,18892,14720,11664,9386,7656,6307].getD i.val 0,
   fun i => [1000000,3252072,1749969,999453,584131,369054,247404,178116,148315,126931,110975,98627,88777,80709,73921,68004].getD i.val 0,
   fun i => [10770989,3587787,2149551,1531919,1187687,967560,822595,731874,654142,587162,528335,475037,424394,372669,314396,243989].getD i.val 0,
   fun i => [0,268488,421802,546620,644075,718666,772283,806965,836855,862337,884180,903263,920530,937044,953962,971499].getD i.val 0⟩

private theorem vecHighOK : decide (highVec vHigh) = true := by row_refl_16_2
theorem vecHigh : highVec vHigh := of_decide_eq_true vecHighOK

private theorem leftHighOK : decide (highTest vHigh 2 0) = true := by row_refl_16_2
theorem leftHigh : highTest vHigh 2 0 := of_decide_eq_true leftHighOK

private theorem rightHighOK : decide (highTest vHigh 2 200) = true := by row_refl_16_2
theorem rightHigh : highTest vHigh 2 200 := of_decide_eq_true rightHighOK

theorem row : LowPass 16 2 121 ∧ HighPass 16 2 :=
  ⟨⟨by decide,by decide,vLow,vecLow,leftLow,rightLow⟩,⟨by decide,vHigh,vecHigh,leftHigh,rightHigh⟩⟩
#print axioms row
end Gap.Grid.Row16C2

/- Integer endpoint witnesses for a row of Table 1. -/
namespace Gap.Grid.Row16C6
open Gap.Grid
elab "row_refl_16_6" : tactic => do
  (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.mkEqRefl (Lean.toExpr true))
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def vLow : Low 16 :=
  ⟨fun i => [1000000,289915,142990,102136,79440,64996,30537,21167,15122,11114,8375,6451,5066,4047,3282,2693].getD i.val 0,
   fun i => [1000000,319844,135019,96442,75011,61373,51931,45007,39712,35532,32148,29353,27005,25005,23280,21778].getD i.val 0,
   fun i => [5090137,1663577,975018,694252,537577,465039,431575,412205,399487,389988,369353,343595,315134,283674,246830,201653].getD i.val 0,
   fun i => [192772,515196,715992,821443,880795,906746,918142,924533,928639,931657,938058,945730,953761,962039,970861,980266].getD i.val 0,
   fun i => [981245,857073,698108,570291,473497,421675,396249,381099,370981,363337,346476,324950,300564,272907,239639,197675].getD i.val 0,
   fun i => [2221697,696127,374957,236753,177863,145525,126669,125304,124880,123992,118408,110417,101332,91716,81719,71376].getD i.val 0,
   fun i => [410444,820721,936341,973098,984547,989575,992071,992239,992291,992399,993061,993958,994904,995819,996676,997461].getD i.val 0,
   fun i => [911887,571329,351090,230386,175116,144010,125666,124333,123919,123051,117588,109751,100817,91334,81449,71196].getD i.val 0,
   1406618⟩

private theorem vecLowOK : decide (lowVec vLow) = true := by row_refl_16_6
theorem vecLow : lowVec vLow := of_decide_eq_true vecLowOK

private theorem leftLowOK : decide (lowTest vLow 6 0) = true := by row_refl_16_6
theorem leftLow : lowTest vLow 6 0 := of_decide_eq_true leftLowOK

private theorem rightLowOK : decide (lowTest vLow 6 126) = true := by row_refl_16_6
theorem rightLow : lowTest vLow 6 126 := of_decide_eq_true rightLowOK

def vHigh : High 16 :=
  ⟨fun i => [1000000,466725,223087,125163,97349,79650,52624,37910,27937,21026,16134,12602,10006,8065,6588,5434].getD i.val 0,
   fun i => [1000000,1582443,793616,429312,245095,170549,144311,125069,110355,98739,89336,81567,75042,69484,64692,60518].getD i.val 0,
   fun i => [9170989,3054454,1829551,1303348,1009909,822106,699518,631503,584270,548520,519154,484105,443831,398071,343188,274614].getD i.val 0,
   fun i => [0,311139,479613,608724,703611,772468,819416,845516,863425,876762,887522,900075,914018,929092,945848,964299].getD i.val 0⟩

private theorem vecHighOK : decide (highVec vHigh) = true := by row_refl_16_6
theorem vecHigh : highVec vHigh := of_decide_eq_true vecHighOK

private theorem leftHighOK : decide (highTest vHigh 6 0) = true := by row_refl_16_6
theorem leftHigh : highTest vHigh 6 0 := of_decide_eq_true leftHighOK

private theorem rightHighOK : decide (highTest vHigh 6 200) = true := by row_refl_16_6
theorem rightHigh : highTest vHigh 6 200 := of_decide_eq_true rightHighOK

theorem row : LowPass 16 6 126 ∧ HighPass 16 6 :=
  ⟨⟨by decide,by decide,vLow,vecLow,leftLow,rightLow⟩,⟨by decide,vHigh,vecHigh,leftHigh,rightHigh⟩⟩
#print axioms row
end Gap.Grid.Row16C6

/- Integer endpoint witnesses for a row of Table 1. -/
namespace Gap.Grid.Row32C2
open Gap.Grid
elab "row_refl_32_2" : tactic => do
  (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.mkEqRefl (Lean.toExpr true))
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def vLow : Low 32 :=
  ⟨fun i => [1000000,287138,193000,109078,66438,42656,28576,19846,14218,10466,7890,6073,4762,3796,3070,2516,2086,1747,1478,1261,1084,939,818,717,633,561,499,447,401,362,328,297].getD i.val 0,
   fun i => [1000000,346288,143212,76934,59838,48958,41427,35903,31679,28345,25646,23416,21543,19947,18571,17373,16320,15388,14556,13810,13136,12525,11969,11459,10992,10561,10162,9793,9449,9129,8830,8550].getD i.val 0,
   fun i => [6560888,2186766,1311822,936758,728319,627188,556903,497127,447159,405343,370088,340084,314297,291923,272336,255046,239661,225869,213415,202087,191707,182119,173182,164762,156719,148895,141086,132994,124133,113639,99981,81376].getD i.val 0,
   fun i => [150677,415874,606240,729806,808332,847163,873656,895452,912888,926758,937833,946747,953989,959932,964858,968980,972461,975426,977975,980184,982114,983816,985332,986695,987940,989095,990192,991270,992382,993603,995038,996704].getD i.val 0,
   fun i => [988584,909423,795282,683654,588726,531333,486544,445156,408208,375657,347083,321976,299838,280228,262768,247136,233063,220320,208716,198084,188280,179173,170643,162572,154831,147273,139704,131835,123189,112914,99487,81109].getD i.val 0,
   fun i => [2989475,969187,552591,369204,266631,223342,194976,169933,148607,130658,115580,102883,92137,82988,75147,68382,62507,57370,52850,48846,45277,42073,39176,36534,34103,31839,29700,27639,25604,23535,21365,19061].getD i.val 0,
   fun i => [317228,718082,875255,938103,966242,975954,981516,985865,989136,991571,993385,994748,995781,996573,997187,997669,998051,998357,998605,998808,998975,999115,999232,999332,999417,999492,999558,999617,999671,999722,999770,999817].getD i.val 0,
   fun i => [948350,695959,483660,346353,257632,217973,191374,167533,146994,129558,114817,102344,91750,82705,74937,68224,62387,57277,52778,48789,45232,42037,39147,36511,34085,31824,29688,27630,25597,23530,21362,19059].getD i.val 0,
   1858145⟩

private theorem vecLowOK : decide (lowVec vLow) = true := by row_refl_32_2
theorem vecLow : lowVec vLow := of_decide_eq_true vecLowOK

private theorem leftLowOK : decide (lowTest vLow 2 0) = true := by row_refl_32_2
theorem leftLow : lowTest vLow 2 0 := of_decide_eq_true leftLowOK

private theorem rightLowOK : decide (lowTest vLow 2 122) = true := by row_refl_32_2
theorem rightLow : lowTest vLow 2 122 := of_decide_eq_true rightLowOK

def vHigh : High 32 :=
  ⟨fun i => [1000000,506459,331039,201514,130062,87351,60590,43214,31590,23608,17996,13967,11016,8817,7151,5871,4872,4084,3455,2947,2533,2193,1910,1674,1475,1307,1163,1040,934,842,762,692].getD i.val 0,
   fun i => [1000000,3310606,1781722,1016962,593903,374997,251238,180748,150333,128537,112301,99764,89799,81688,74957,69279,64423,60221,56547,53307,50426,47847,45525,43421,41506,39755,38146,36661,35283,33996,32780,31610].getD i.val 0,
   fun i => [11267029,3755354,2252822,1608737,1250796,1022916,873610,780864,702959,637575,582345,535276,494781,459618,428815,401607,377386,355662,336035,318174,301797,286659,272537,259218,246477,234061,221637,208722,194522,177623,155518,125284].getD i.val 0,
   fun i => [0,257318,405712,527923,624451,699050,753094,788170,818092,843197,864149,881639,896289,908621,919062,927960,935592,942182,947911,952926,957350,961282,964809,968005,970941,973683,976306,978903,981600,984587,988121,992242].getD i.val 0⟩

private theorem vecHighOK : decide (highVec vHigh) = true := by row_refl_32_2
theorem vecHigh : highVec vHigh := of_decide_eq_true vecHighOK

private theorem leftHighOK : decide (highTest vHigh 2 0) = true := by row_refl_32_2
theorem leftHigh : highTest vHigh 2 0 := of_decide_eq_true leftHighOK

private theorem rightHighOK : decide (highTest vHigh 2 200) = true := by row_refl_32_2
theorem rightHigh : highTest vHigh 2 200 := of_decide_eq_true rightHighOK

theorem row : LowPass 32 2 122 ∧ HighPass 32 2 :=
  ⟨⟨by decide,by decide,vLow,vecLow,leftLow,rightLow⟩,⟨by decide,vHigh,vecHigh,leftHigh,rightHigh⟩⟩
#print axioms row
end Gap.Grid.Row32C2

/- Integer endpoint witnesses for a row of Table 1. -/
namespace Gap.Grid.Row32C6
open Gap.Grid
elab "row_refl_32_6" : tactic => do
  (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.mkEqRefl (Lean.toExpr true))
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def vLow : Low 32 :=
  ⟨fun i => [1000000,291035,144479,103200,80267,65673,30466,21080,15031,11026,8291,6370,4988,3971,3209,2627,2177,1823,1541,1314,1129,978,852,747,658,583,519,465,417,376,341,309].getD i.val 0,
   fun i => [1000000,322875,135329,96664,75183,61514,52050,45111,39804,35614,32222,29420,27067,25062,23334,21828,20506,19334,18289,17351,16505,15737,15038,14398,13810,13269,12768,12304,11872,11470,11094,10742].getD i.val 0,
   fun i => [5458219,1787417,1052143,751263,584034,504457,467395,446161,432909,424093,405674,383746,361569,340433,320788,302726,286183,271034,257134,244337,232501,221493,211184,201444,192133,183089,174100,164857,154853,143187,128263,108223].getD i.val 0,
   fun i => [180209,488247,688916,799514,863514,892828,905929,913227,917696,920630,926651,933616,940415,946646,952205,957104,961403,965176,968494,971422,974019,976336,978418,980306,982037,983648,985179,986680,988220,989902,991873,994193].getD i.val 0,
   fun i => [983630,872706,724841,600648,504324,450396,423429,407449,397281,390435,375920,358273,340027,322272,305458,289742,275139,261597,249034,237356,226462,216253,206628,197479,188683,180097,171521,162663,153031,141743,127222,107596].getD i.val 0,
   fun i => [2341650,737842,402082,257721,183848,150421,139797,137824,137315,136722,131645,124430,116542,108707,101264,94353,88011,82224,76955,72156,67778,63771,60089,56687,53523,50554,47734,45014,42335,39623,36791,33783].getD i.val 0,
   fun i => [392735,804670,927808,968356,983515,988874,990368,990634,990702,990781,991444,992346,993276,994142,994910,995577,996148,996635,997051,997405,997709,997971,998198,998396,998569,998723,998861,998987,999104,999214,999322,999428].getD i.val 0,
   fun i => [919653,593722,373057,249568,180819,148749,138452,136535,136040,135463,130520,123479,115760,108072,100750,93937,87674,81949,76730,71970,67624,63643,59982,56598,53448,50491,47681,44970,42299,39593,36768,33765].getD i.val 0,
   1462351⟩

private theorem vecLowOK : decide (lowVec vLow) = true := by row_refl_32_6
theorem vecLow : lowVec vLow := of_decide_eq_true vecLowOK

private theorem leftLowOK : decide (lowTest vLow 6 0) = true := by row_refl_32_6
theorem leftLow : lowTest vLow 6 0 := of_decide_eq_true leftLowOK

private theorem rightLowOK : decide (lowTest vLow 6 127) = true := by row_refl_32_6
theorem rightLow : lowTest vLow 6 127 := of_decide_eq_true rightLowOK

def vHigh : High 32 :=
  ⟨fun i => [1000000,462423,220942,126197,98153,80308,51613,37032,27182,20378,15574,12112,9570,7670,6229,5119,4252,3567,3019,2577,2216,1919,1673,1466,1293,1145,1020,912,819,739,669,607].getD i.val 0,
   fun i => [1000000,1621422,814671,441143,252080,173869,147120,127504,112504,100661,91075,83155,76503,70836,65951,61696,57957,54645,51692,49041,46649,44479,42502,40694,39033,37502,36087,34775,33555,32417,31355,30359].getD i.val 0,
   fun i => [9667029,3222020,1932822,1380165,1073018,877461,750533,680492,633087,598933,573165,544344,514218,485020,457607,432233,408878,387410,367650,349409,332496,316726,301917,287882,274417,261279,248144,234534,219660,202108,179373,148532].getD i.val 0,
   fun i => [0,296415,459517,586728,681776,751658,799794,826736,844912,857895,867592,878304,889311,899752,909313,917922,925615,932468,938576,944031,948920,953324,957318,960970,964347,967519,970563,973580,976713,980180,984289,989147].getD i.val 0⟩

private theorem vecHighOK : decide (highVec vHigh) = true := by row_refl_32_6
theorem vecHigh : highVec vHigh := of_decide_eq_true vecHighOK

private theorem leftHighOK : decide (highTest vHigh 6 0) = true := by row_refl_32_6
theorem leftHigh : highTest vHigh 6 0 := of_decide_eq_true leftHighOK

private theorem rightHighOK : decide (highTest vHigh 6 200) = true := by row_refl_32_6
theorem rightHigh : highTest vHigh 6 200 := of_decide_eq_true rightHighOK

theorem row : LowPass 32 6 127 ∧ HighPass 32 6 :=
  ⟨⟨by decide,by decide,vLow,vecLow,leftLow,rightLow⟩,⟨by decide,vHigh,vecHigh,leftHigh,rightHigh⟩⟩
#print axioms row
end Gap.Grid.Row32C6

/- Integer endpoint witnesses for a row of Table 1. -/
namespace Gap.Grid.Row4C2
open Gap.Grid
elab "row_refl_4_2" : tactic => do
  (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.mkEqRefl (Lean.toExpr true))
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def vLow : Low 4 :=
  ⟨fun i => [1000000,275563,198080,112130].getD i.val 0,
   fun i => [1000000,300022,117874,74290].getD i.val 0,
   fun i => [3836155,1219303,647582,353880].getD i.val 0,
   fun i => [252247,634143,839368,942711].getD i.val 0,
   fun i => [967664,773216,543562,333609].getD i.val 0,
   fun i => [1849013,560210,275370,139498].getD i.val 0,
   fun i => [475712,872426,964113,990408].getD i.val 0,
   fun i => [879602,488744,265490,138162].getD i.val 0,
   1237704⟩

private theorem vecLowOK : decide (lowVec vLow) = true := by row_refl_4_2
theorem vecLow : lowVec vLow := of_decide_eq_true vecLowOK

private theorem leftLowOK : decide (lowTest vLow 2 0) = true := by row_refl_4_2
theorem leftLow : lowTest vLow 2 0 := of_decide_eq_true leftLowOK

private theorem rightLowOK : decide (lowTest vLow 2 105) = true := by row_refl_4_2
theorem rightLow : lowTest vLow 2 105 := of_decide_eq_true rightLowOK

def vHigh : High 4 :=
  ⟨fun i => [1000000,687840,476099,304281].getD i.val 0,
   fun i => [1000000,3772776,2076771,1189201].getD i.val 0,
   fun i => [8030771,2563750,1378251,777457].getD i.val 0,
   fun i => [0,363387,587262,789473].getD i.val 0⟩

private theorem vecHighOK : decide (highVec vHigh) = true := by row_refl_4_2
theorem vecHigh : highVec vHigh := of_decide_eq_true vecHighOK

private theorem leftHighOK : decide (highTest vHigh 2 0) = true := by row_refl_4_2
theorem leftHigh : highTest vHigh 2 0 := of_decide_eq_true leftHighOK

private theorem rightHighOK : decide (highTest vHigh 2 200) = true := by row_refl_4_2
theorem rightHigh : highTest vHigh 2 200 := of_decide_eq_true rightHighOK

theorem row : LowPass 4 2 105 ∧ HighPass 4 2 :=
  ⟨⟨by decide,by decide,vLow,vecLow,leftLow,rightLow⟩,⟨by decide,vHigh,vecHigh,leftHigh,rightHigh⟩⟩
#print axioms row
end Gap.Grid.Row4C2

/- Integer endpoint witnesses for a row of Table 1. -/
namespace Gap.Grid.Row8C6
open Gap.Grid
elab "row_refl_8_6" : tactic => do
  (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.mkEqRefl (Lean.toExpr true))
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def vLow : Low 8 :=
  ⟨fun i => [1000000,282633,136560,97543,75867,62073,30800,21475].getD i.val 0,
   fun i => [1000000,306679,133672,95480,74263,60761,51413,44558].getD i.val 0,
   fun i => [4238435,1371070,781079,539603,396436,325560,272625,215117].getD i.val 0,
   fun i => [229630,589271,788088,880050,929613,950876,964787,977634].getD i.val 0,
   fun i => [973279,807936,615562,474880,368534,309569,263027,210308].getD i.val 0,
   fun i => [1887065,577744,294870,202845,157769,129084,109225,94662].getD i.val 0,
   fun i => [468239,865876,959168,980039,987781,991770,994086,995548].getD i.val 0,
   fun i => [883602,500257,282832,198798,155843,128023,108581,94242].getD i.val 0,
   1241327⟩

private theorem vecLowOK : decide (lowVec vLow) = true := by row_refl_8_6
theorem vecLow : lowVec vLow := of_decide_eq_true vecLowOK

private theorem leftLowOK : decide (lowTest vLow 6 0) = true := by row_refl_8_6
theorem leftLow : lowTest vLow 6 0 := of_decide_eq_true leftLowOK

private theorem rightLowOK : decide (lowTest vLow 6 121) = true := by row_refl_8_6
theorem rightLow : lowTest vLow 6 121 := of_decide_eq_true rightLowOK

def vHigh : High 8 :=
  ⟨fun i => [1000000,487187,234539,123417,94060,76958,57818,42305].getD i.val 0,
   fun i => [1000000,1536783,769116,414935,235185,166572,140946,122153].getD i.val 0,
   fun i => [8202029,2715069,1604426,1115753,829370,626836,465099,329276].getD i.val 0,
   fun i => [0,345616,528945,667421,769718,847297,906726,949832].getD i.val 0⟩

private theorem vecHighOK : decide (highVec vHigh) = true := by row_refl_8_6
theorem vecHigh : highVec vHigh := of_decide_eq_true vecHighOK

private theorem leftHighOK : decide (highTest vHigh 6 0) = true := by row_refl_8_6
theorem leftHigh : highTest vHigh 6 0 := of_decide_eq_true leftHighOK

private theorem rightHighOK : decide (highTest vHigh 6 200) = true := by row_refl_8_6
theorem rightHigh : highTest vHigh 6 200 := of_decide_eq_true rightHighOK

theorem row : LowPass 8 6 121 ∧ HighPass 8 6 :=
  ⟨⟨by decide,by decide,vLow,vecLow,leftLow,rightLow⟩,⟨by decide,vHigh,vecHigh,leftHigh,rightHigh⟩⟩
#print axioms row
end Gap.Grid.Row8C6

