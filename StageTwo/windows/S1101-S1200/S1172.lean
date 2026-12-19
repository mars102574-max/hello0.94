import Direct300.Schedule

namespace Direct300.S1172

def slice : Slice := ⟨4421107121, 4424694651, 13630778901, 13642410871, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 224221 := by decide +kernel

def plan : Schedule 4421107121 4424694651 13630778901 13642410871 :=
  .leaf slice bounds.1

end Direct300.S1172
