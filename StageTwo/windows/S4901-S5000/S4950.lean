import Direct300.Schedule

namespace Direct300.S4950

def slice : Slice := ⟨17453279290, 17456643790, 57624723893, 57636367844, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210282 := by decide +kernel

def plan : Schedule 17453279290 17456643790 57624723893 57636367844 :=
  .leaf slice bounds.1

end Direct300.S4950
