import Direct300.Schedule

namespace Direct300.S9040

def slice : Slice := ⟨31017698692, 31020976519, 105248476961, 105260120911, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204865 := by decide +kernel

def plan : Schedule 31017698692 31020976519 105248476961 105260120911 :=
  .leaf slice bounds.1

end Direct300.S9040
