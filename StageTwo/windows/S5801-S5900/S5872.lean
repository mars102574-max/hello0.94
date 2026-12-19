import Direct300.Schedule

namespace Direct300.S5872

def slice : Slice := ⟨20543464222, 20546803689, 68360445246, 68372089195, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208717 := by decide +kernel

def plan : Schedule 20543464222 20546803689 68360445246 68372089195 :=
  .leaf slice bounds.1

end Direct300.S5872
