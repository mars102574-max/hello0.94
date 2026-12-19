import Direct300.Schedule

namespace Direct300.S9145

def slice : Slice := ⟨31361786123, 31365062331, 106471091648, 106482735600, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 204763 := by decide +kernel

def plan : Schedule 31361786123 31365062331 106471091648 106482735600 :=
  .leaf slice bounds.1

end Direct300.S9145
