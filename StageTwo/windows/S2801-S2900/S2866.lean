import Direct300.Schedule

namespace Direct300.S2866

def slice : Slice := ⟨10363546374, 10366993805, 33357137997, 33368783008, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 215465 := by decide +kernel

def plan : Schedule 10363546374 10366993805 33357137997 33368783008 :=
  .leaf slice bounds.1

end Direct300.S2866
