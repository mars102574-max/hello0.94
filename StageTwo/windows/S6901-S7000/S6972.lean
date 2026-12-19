import Direct300.Schedule

namespace Direct300.S6972

def slice : Slice := ⟨24202827327, 24206141994, 81168789593, 81180433541, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207167 := by decide +kernel

def plan : Schedule 24202827327 24206141994 81168789593 81180433541 :=
  .leaf slice bounds.1

end Direct300.S6972
