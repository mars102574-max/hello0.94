import Direct300.Schedule

namespace Direct300.S2471

def slice : Slice := ⟨8997357858, 9000828400, 28757359274, 28769004283, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216909 := by decide +kernel

def plan : Schedule 8997357858 9000828400 28757359274 28769004283 :=
  .leaf slice bounds.1

end Direct300.S2471
