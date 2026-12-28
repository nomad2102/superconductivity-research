import PanelSetA
import PanelSetB
import PanelSetC
import PanelSetD
import PanelSetE
import PanelSetF
import PanelSetG

namespace Gap.Panel
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def panel : List Case :=
  group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7 ++ group8 ++ group9 ++ group10 ++ group11 ++ group12 ++ group13 ++ group14

theorem checked : ∀ c ∈ panel, c.valid = true := by
  apply List.all_eq_true.mp
  simp only [panel,List.all_append,Bool.and_self,
    group0_checked, group1_checked, group2_checked, group3_checked, group4_checked, group5_checked, group6_checked, group7_checked, group8_checked, group9_checked, group10_checked, group11_checked, group12_checked, group13_checked, group14_checked]

theorem coverage : panel.map Case.key = grid := by decide
theorem complete : totals panel = (210,110,100,90) := by decide
theorem archive : totals (panel.filter (fun c => decide (c.model < 11))) =
    (154,88,66,74) := by decide
theorem figure : totals (panel.filter (fun c => decide (c.model = 11))) =
    (14,6,8,6) := by decide
theorem sensitivity : totals (panel.filter (fun c => decide (12 ≤ c.model))) =
    (42,16,26,10) := by decide
theorem by_cutoff :
    (panel.filter (fun c => c.zero && decide (c.cutoff = 32))).length = 55 ∧
    (panel.filter (fun c => c.zero && decide (c.cutoff = 64))).length = 55 := by decide

def zeroPairs (n : Nat) :=
  (panel.filter (fun c => c.zero && decide (c.cutoff = n))).map fun c => (c.model, c.temp)

theorem changed :
    (zeroPairs 64).filter (fun k => !(zeroPairs 32).contains k) = [(0,2)] ∧
    (zeroPairs 32).filter (fun k => !(zeroPairs 64).contains k) = [(6,4)] := by decide

#print axioms checked
#print axioms coverage
#print axioms complete
#print axioms archive
#print axioms figure
#print axioms sensitivity
#print axioms by_cutoff
#print axioms changed
end Gap.Panel
