import Direct300.Schedule

namespace Direct300.S8306

def slice : Slice := ⟨28607459519, 28610749267, 96701818100, 96713462047, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205610 := by decide +kernel

def plan : Schedule 28607459519 28610749267 96701818100 96713462047 :=
  .leaf slice bounds.1

end Direct300.S8306
