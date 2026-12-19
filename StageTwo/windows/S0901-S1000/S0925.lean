import Direct300.Schedule

namespace Direct300.S0925

def slice : Slice := ⟨3530233694, 3533861274, 10757682404, 10769314373, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 226724 := by decide +kernel

def plan : Schedule 3530233694 3533861274 10757682404 10769314373 :=
  .leaf slice bounds.1

end Direct300.S0925
