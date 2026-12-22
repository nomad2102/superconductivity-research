import AreaSecant

/- The lower witnesses are evaluated directly in the finite quadratic forms.
   Only the two closed rational comparisons below use the native compiler. -/
namespace Area
open Finset
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Lower

def sumQ (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => sumQ f n + f n

def energyQ (n : ℕ) (y : ℕ → ℚ) :=
  sumQ (fun i => (2 * (i : ℚ) + 1) * y i ^ 2) n

def entryQ (f : ℕ → ℚ) (i m : ℕ) : ℚ :=
  (if i < m then f (m-i) else if m < i then f (i-m) else 0) + f (i+m+1)

def formQ (f : ℕ → ℚ) (n : ℕ) (y : ℕ → ℚ) : ℚ :=
  sumQ (fun i => sumQ (fun m => entryQ f i m * y i * y m) n) n -
    sumQ (fun i => 2 * sumQ (fun k => f (k+1)) i * y i ^ 2) n

lemma castSum (f : ℕ → ℚ) (n : ℕ) :
    (sumQ f n : ℝ) = ∑ i ∈ range n, (f i : ℝ) := by
  induction n with
  | zero => simp [sumQ]
  | succ n ih => rw [sumQ, Rat.cast_add, ih, sum_range_succ]

lemma castEntry (f : ℕ → ℚ) (i m : ℕ) :
    (entryQ f i m : ℝ) = entry (fun j => (f j : ℝ)) i m := by
  unfold entryQ entry
  split_ifs <;> simp

lemma castEnergy (n : ℕ) (y : ℕ → ℚ) :
    (energyQ n y : ℝ) = energy n (fun j => (y j : ℝ)) := by
  simp [energyQ, energy, castSum, p]

lemma castForm (f : ℕ → ℚ) (n : ℕ) (y : ℕ → ℚ) :
    (formQ f n y : ℝ) = form (fun j => (f j : ℝ)) n (fun j => (y j : ℝ)) := by
  simp [formQ, form, castSum, castEntry, loss]

theorem transfer (f y : ℕ → ℚ) (n : ℕ) (c : ℚ) (g : ℕ → ℝ) (r : ℝ)
    (hf : ∀ j, (f j : ℝ) = g j) (hc : (c : ℝ) = r)
    (h : 0 < energyQ n y ∧ c * energyQ n y < formQ f n y) :
    0 < energy n (fun j => (y j : ℝ)) ∧
      r * energy n (fun j => (y j : ℝ)) < form g n (fun j => (y j : ℝ)) := by
  have h₀ := (Rat.cast_pos (K := ℝ)).mpr h.1
  have h₁ := (Rat.cast_lt (K := ℝ)).mpr h.2
  rw [castEnergy] at h₀
  rw [Rat.cast_mul, hc, castEnergy, castForm, (funext hf)] at h₁
  exact ⟨h₀,h₁⟩

def areaQ (j : ℕ) : ℚ := (120557/100000) / ((120557/100000)^2 + (j : ℚ)^2)
def gammaQ (j : ℕ) : ℚ := 1 / (j : ℚ)^2

-- Trial vectors from studies/area-certificate/witnesses.json
def areaTrial : List ℕ := [10000000000000, 2595237246023, 1033256351357, 486789816150, 257851317689, 149418973123, 92956880428, 61222979231, 42233063075, 30261985935, 22379120604, 16993517474, 13196779333, 10447076945, 8408703908, 6866624230, 5679001853, 4749825397, 4012586569, 3420254405, 2938949511, 2543855141, 2216515609, 1943015436, 1712729611, 1517451460, 1350774664, 1207649175, 1084057912, 976778556, 883206069, 801219067, 729078253, 665348491, 608838528, 558553984, 513660416, 473454097, 437338735, 404806814, 375424548, 348819681, 324671541, 302702885, 282673193, 264373112, 247619845, 232253302, 218132874, 205134725, 193149501, 182080392, 171841485, 162356359, 153556882, 145382183, 137777763, 130694733, 124089147, 117921431, 112155884, 106760243, 101705300, 96964575, 92514017, 88331752, 84397856, 80694152, 77204039, 73912331, 70805117, 67869642, 65094193, 62468001, 59981156, 57624523, 55389675, 53268831, 51254793, 49340900, 47520975, 45789290, 44140519, 42569708, 41072233, 39643777, 38280284, 36977930, 35733073, 34542181, 33401722, 32307932, 31256283, 30240043, 29245778, 28240861]
def gammaTrial : List ℕ := [10000000000000, 2285743208454, 704052777600, 275040136714, 129192234505, 69558544467, 41394252651, 26538087824, 18006351439, 12770486886, 9383175037, 7096069925, 5496445142, 4344165510, 3493095783, 2850845752, 2357057930, 1971164234, 1665210542, 1419506980, 1219911450, 1056087681, 920361491, 806953698, 711455664, 630464436, 561324833, 501944468, 450659286, 406134615, 367291512, 333251347, 303293707, 276824118, 253349078, 232456592, 213800888, 197090314, 182077709, 168552674, 156335348, 145271360, 135227706, 126089379, 117756589, 110142463, 103171137, 96776161, 90899161, 85488723, 80499434, 75891089, 71628001, 67678425, 64014052, 60609590, 57442391, 54492134, 51740554, 49171198, 46769225, 44521220, 42415036, 40439662, 38585094, 36842234, 35202795, 33659215, 32204586, 30832590, 29537440, 28313828, 27156879, 26062113, 25025405, 24042953, 23111252, 22227063, 21387391, 20589466, 19830718, 19108768, 18421401, 17766563, 17142337, 16546939, 15978697, 15436048, 14917514, 14421690, 13947211, 13492692, 13056585, 12636706, 12228079, 11803012]
def yA (i : ℕ) : ℚ := areaTrial.getD i 0
def yG (i : ℕ) : ℚ := gammaTrial.getD i 0

theorem area_arithmetic :
    0 < energyQ 96 yA ∧ (7252927 / 10000000) * energyQ 96 yA < formQ areaQ 96 yA := by
  native_decide

theorem gamma_arithmetic :
    0 < energyQ 96 yG ∧ (13181401 / 10000000) * energyQ 96 yG < formQ gammaQ 96 yG := by
  native_decide

end Lower

theorem area_lower : ∃ (x : ℝ) (n : ℕ) (y : ℕ → ℝ),
    0 < x ∧ 0 < energy n y ∧ 0.7252927 * energy n y < form (line x) n y := by
  refine ⟨1.20557, 96, fun j => (Lower.yA j : ℝ), by norm_num, ?_⟩
  exact Lower.transfer Lower.areaQ Lower.yA 96 (7252927/10000000) (line 1.20557)
    0.7252927 (by intro j; norm_num [Lower.areaQ, line]) (by norm_num) Lower.area_arithmetic

theorem gamma_lower : ∃ (n : ℕ) (y : ℕ → ℝ),
    0 < energy n y ∧ 1.3181401 * energy n y < form (fun j => 1 / (j:ℝ)^2) n y := by
  refine ⟨96, fun j => (Lower.yG j : ℝ), ?_⟩
  exact Lower.transfer Lower.gammaQ Lower.yG 96 (13181401/10000000) (fun j => 1 / (j:ℝ)^2)
    1.3181401 (by intro j; simp [Lower.gammaQ]) (by norm_num) Lower.gamma_arithmetic

#print axioms Lower.transfer
#print axioms Lower.area_arithmetic
#print axioms Lower.gamma_arithmetic
#print axioms area_lower
#print axioms gamma_lower
end Area
