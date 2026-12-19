import Direct300.Schedule

namespace Direct300.S7502

def slice : Slice := ⟨25956794104, 25960098298, 87340082775, 87351726724, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206513 := by decide +kernel

def plan : Schedule 25956794104 25960098298 87340082775 87351726724 :=
  .leaf slice bounds.1

end Direct300.S7502
