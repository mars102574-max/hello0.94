import Direct300.Schedule

namespace Direct300.S2752

def slice : Slice := ⟨9970179898, 9973633625, 32029606922, 32041251932, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215858 := by decide +kernel

def plan : Schedule 9970179898 9973633625 32029606922 32041251932 :=
  .leaf slice bounds.1

end Direct300.S2752
