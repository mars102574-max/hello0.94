import Direct300.Schedule

namespace Direct300.S2538

def slice : Slice := ⟨9229745179, 9233211529, 29537574906, 29549219913, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 216647 := by decide +kernel

def plan : Schedule 9229745179 9233211529 29537574906 29549219913 :=
  .leaf slice bounds.1

end Direct300.S2538
