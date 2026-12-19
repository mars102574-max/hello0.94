import Direct300.Schedule

namespace Direct300.S1862

def slice : Slice := ⟨6870788845, 6874304342, 21665548529, 21677193541, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 219719 := by decide +kernel

def plan : Schedule 6870788845 6874304342 21665548529 21677193541 :=
  .leaf slice bounds.1

end Direct300.S1862
