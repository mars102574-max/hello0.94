import Direct300.Schedule

namespace Direct300.S5303

def slice : Slice := ⟨18639140897, 18642495257, 61735038035, 61746681982, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 209648 := by decide +kernel

def plan : Schedule 18639140897 18642495257 61735038035 61746681982 :=
  .leaf slice bounds.1

end Direct300.S5303
