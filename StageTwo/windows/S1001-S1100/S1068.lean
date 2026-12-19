import Direct300.Schedule

namespace Direct300.S1068

def slice : Slice := ⟨4047197585, 4050800736, 12421054062, 12432686029, 11631967⟩

theorem bounds : slice.Valid ∧ slice.pages = 225197 := by decide +kernel

def plan : Schedule 4047197585 4050800736 12421054062 12432686029 :=
  .leaf slice bounds.1

end Direct300.S1068
