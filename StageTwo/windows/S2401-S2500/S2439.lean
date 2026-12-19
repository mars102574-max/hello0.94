import Direct300.Schedule

namespace Direct300.S2439

def slice : Slice := ⟨8886266822, 8889739410, 28384718971, 28396363980, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217037 := by decide +kernel

def plan : Schedule 8886266822 8889739410 28384718971 28396363980 :=
  .leaf slice bounds.1

end Direct300.S2439
