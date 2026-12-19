import Direct300.Schedule

namespace Direct300.S5775

def slice : Slice := ⟨20219417421, 20222759313, 67230982154, 67242626102, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208869 := by decide +kernel

def plan : Schedule 20219417421 20222759313 67230982154 67242626102 :=
  .leaf slice bounds.1

end Direct300.S5775
