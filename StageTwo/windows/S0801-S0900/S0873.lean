import Direct300.Schedule

namespace Direct300.S0873

def slice : Slice := ⟨3341339287, 3344976790, 10152819985, 10164451955, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 227344 := by decide +kernel

def plan : Schedule 3341339287 3344976790 10152819985 10164451955 :=
  .leaf slice bounds.1

end Direct300.S0873
