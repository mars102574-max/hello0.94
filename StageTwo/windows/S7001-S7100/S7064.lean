import Direct300.Schedule

namespace Direct300.S7064

def slice : Slice := ⟨24507691028, 24511003817, 82240032936, 82251676888, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 207050 := by decide +kernel

def plan : Schedule 24507691028 24511003817 82240032936 82251676888 :=
  .leaf slice bounds.1

end Direct300.S7064
