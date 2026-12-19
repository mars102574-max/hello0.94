import Direct300.Schedule

namespace Direct300.S2753

def slice : Slice := ⟨9973633625, 9977087295, 32041251932, 32052896941, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215855 := by decide +kernel

def plan : Schedule 9973633625 9977087295 32041251932 32052896941 :=
  .leaf slice bounds.1

end Direct300.S2753
