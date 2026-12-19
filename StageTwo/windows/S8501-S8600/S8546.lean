import Direct300.Schedule

namespace Direct300.S8546

def slice : Slice := ⟨29396516327, 29399802056, 99496365956, 99508009906, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205359 := by decide +kernel

def plan : Schedule 29396516327 29399802056 99496365956 99508009906 :=
  .leaf slice bounds.1

end Direct300.S8546
