import Direct300.Schedule

namespace Direct300.S5302

def slice : Slice := ⟨18635786508, 18639140897, 61723394082, 61735038035, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 209650 := by decide +kernel

def plan : Schedule 18635786508 18639140897 61723394082 61735038035 :=
  .leaf slice bounds.1

end Direct300.S5302
