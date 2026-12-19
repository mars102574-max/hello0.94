import Direct300.Schedule

namespace Direct300.S2047

def slice : Slice := ⟨7519735417, 7523235738, 23819875276, 23831520284, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 218771 := by decide +kernel

def plan : Schedule 7519735417 7523235738 23819875276 23831520284 :=
  .leaf slice bounds.1

end Direct300.S2047
