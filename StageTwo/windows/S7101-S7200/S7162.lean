import Direct300.Schedule

namespace Direct300.S7162

def slice : Slice := ⟨24832248418, 24835559234, 83381139979, 83392783927, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206926 := by decide +kernel

def plan : Schedule 24832248418 24835559234 83381139979 83392783927 :=
  .leaf slice bounds.1

end Direct300.S7162
