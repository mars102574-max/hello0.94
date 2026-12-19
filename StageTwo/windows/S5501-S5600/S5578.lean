import Direct300.Schedule

namespace Direct300.S5578

def slice : Slice := ⟨19560566389, 19563913346, 64937124118, 64948768069, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209185 := by decide +kernel

def plan : Schedule 19560566389 19563913346 64937124118 64948768069 :=
  .leaf slice bounds.1

end Direct300.S5578
