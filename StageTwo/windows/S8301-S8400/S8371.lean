import Direct300.Schedule

namespace Direct300.S8371

def slice : Slice := ⟨28821257891, 28824546539, 97458674810, 97470318760, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205541 := by decide +kernel

def plan : Schedule 28821257891 28824546539 97458674810 97470318760 :=
  .leaf slice bounds.1

end Direct300.S8371
