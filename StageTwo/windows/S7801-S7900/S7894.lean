import Direct300.Schedule

namespace Direct300.S7894

def slice : Slice := ⟨27250609288, 27253906239, 91904510945, 91916154892, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206060 := by decide +kernel

def plan : Schedule 27250609288 27253906239 91904510945 91916154892 :=
  .leaf slice bounds.1

end Direct300.S7894
