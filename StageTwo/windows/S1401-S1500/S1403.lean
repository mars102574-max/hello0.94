import Direct300.Schedule

namespace Direct300.S1403

def slice : Slice := ⟨5247111936, 5250673553, 16320489203, 16332134211, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 222602 := by decide +kernel

def plan : Schedule 5247111936 5250673553 16320489203 16332134211 :=
  .leaf slice bounds.1

end Direct300.S1403
