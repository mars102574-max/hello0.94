import Direct300.Schedule

namespace Direct300.S1400

def slice : Slice := ⟨5236426377, 5239988348, 16285554174, 16297199184, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 222624 := by decide +kernel

def plan : Schedule 5236426377 5239988348 16285554174 16297199184 :=
  .leaf slice bounds.1

end Direct300.S1400
