import Direct300.Schedule

namespace Direct300.S9115

def slice : Slice := ⟨31263492763, 31266769432, 106121773166, 106133417119, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 204792 := by decide +kernel

def plan : Schedule 31263492763 31266769432 106121773166 106133417119 :=
  .leaf slice bounds.1

end Direct300.S9115
