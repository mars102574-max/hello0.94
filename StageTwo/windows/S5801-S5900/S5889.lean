import Direct300.Schedule

namespace Direct300.S5889

def slice : Slice := ⟨20600231799, 20603570846, 68558392384, 68570036335, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208691 := by decide +kernel

def plan : Schedule 20600231799 20603570846 68558392384 68570036335 :=
  .leaf slice bounds.1

end Direct300.S5889
