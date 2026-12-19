import Direct300.Schedule

namespace Direct300.S0689

def slice : Slice := ⟨2668395384, 2672074036, 8012537576, 8024169545, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 229916 := by decide +kernel

def plan : Schedule 2668395384 2672074036 8012537576 8024169545 :=
  .leaf slice bounds.1

end Direct300.S0689
