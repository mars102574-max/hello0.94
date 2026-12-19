import Direct300.Schedule

namespace Direct300.S4710

def slice : Slice := ⟨16644921261, 16648293114, 54830176036, 54841819986, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210741 := by decide +kernel

def plan : Schedule 16644921261 16648293114 54830176036 54841819986 :=
  .leaf slice bounds.1

end Direct300.S4710
