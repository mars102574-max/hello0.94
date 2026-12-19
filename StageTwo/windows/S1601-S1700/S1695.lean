import Direct300.Schedule

namespace Direct300.S1695

def slice : Slice := ⟨6282447365, 6285978043, 19720831957, 19732476966, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 220668 := by decide +kernel

def plan : Schedule 6282447365 6285978043 19720831957 19732476966 :=
  .leaf slice bounds.1

end Direct300.S1695
