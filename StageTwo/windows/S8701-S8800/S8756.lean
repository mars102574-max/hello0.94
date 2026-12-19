import Direct300.Schedule

namespace Direct300.S8756

def slice : Slice := ⟨30086160607, 30089442918, 101941595330, 101953239281, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205145 := by decide +kernel

def plan : Schedule 30086160607 30089442918 101941595330 101953239281 :=
  .leaf slice bounds.1

end Direct300.S8756
