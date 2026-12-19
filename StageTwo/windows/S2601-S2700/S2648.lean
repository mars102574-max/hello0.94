import Direct300.Schedule

namespace Direct300.S2648

def slice : Slice := ⟨9610679712, 9614139435, 30818525941, 30830170950, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216233 := by decide +kernel

def plan : Schedule 9610679712 9614139435 30818525941 30830170950 :=
  .leaf slice bounds.1

end Direct300.S2648
