import Direct300.Schedule

namespace Direct300.S5943

def slice : Slice := ⟨20780505093, 20783842813, 69187165652, 69198809602, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208608 := by decide +kernel

def plan : Schedule 20780505093 20783842813 69187165652 69198809602 :=
  .leaf slice bounds.1

end Direct300.S5943
