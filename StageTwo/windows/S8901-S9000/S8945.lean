import Direct300.Schedule

namespace Direct300.S8945

def slice : Slice := ⟨30706234115, 30709513425, 104142301768, 104153945719, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204957 := by decide +kernel

def plan : Schedule 30706234115 30709513425 104142301768 104153945719 :=
  .leaf slice bounds.1

end Direct300.S8945
