import Direct300.Schedule

namespace Direct300.S2647

def slice : Slice := ⟨9607219931, 9610679712, 30806880933, 30818525941, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 216237 := by decide +kernel

def plan : Schedule 9607219931 9610679712 30806880933 30818525941 :=
  .leaf slice bounds.1

end Direct300.S2647
