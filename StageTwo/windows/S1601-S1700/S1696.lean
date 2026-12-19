import Direct300.Schedule

namespace Direct300.S1696

def slice : Slice := ⟨6285978043, 6289508625, 19732476966, 19744121975, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 220662 := by decide +kernel

def plan : Schedule 6285978043 6289508625 19732476966 19744121975 :=
  .leaf slice bounds.1

end Direct300.S1696
