import Direct300.Schedule

namespace Direct300.S7905

def slice : Slice := ⟨27286874769, 27290171524, 92032594385, 92044238338, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 206048 := by decide +kernel

def plan : Schedule 27286874769 27290171524 92032594385 92044238338 :=
  .leaf slice bounds.1

end Direct300.S7905
