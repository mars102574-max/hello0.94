import Direct300.Schedule

namespace Direct300.S1402

def slice : Slice := ⟨5243550201, 5247111936, 16308844194, 16320489203, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 222609 := by decide +kernel

def plan : Schedule 5243550201 5247111936 16308844194 16320489203 :=
  .leaf slice bounds.1

end Direct300.S1402
