import Direct300.Schedule

namespace Direct300.S0781

def slice : Slice := ⟨3005811902, 3009468653, 9082678781, 9094310750, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 228547 := by decide +kernel

def plan : Schedule 3005811902 3009468653 9082678781 9094310750 :=
  .leaf slice bounds.1

end Direct300.S0781
