import Direct300.Schedule

namespace Direct300.S5827

def slice : Slice := ⟨20393162479, 20396503066, 67836467522, 67848111471, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208787 := by decide +kernel

def plan : Schedule 20393162479 20396503066 67836467522 67848111471 :=
  .leaf slice bounds.1

end Direct300.S5827
