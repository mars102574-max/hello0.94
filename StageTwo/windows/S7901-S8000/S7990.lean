import Direct300.Schedule

namespace Direct300.S7990

def slice : Slice := ⟨27567035053, 27570330291, 93022330085, 93033974036, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205953 := by decide +kernel

def plan : Schedule 27567035053 27570330291 93022330085 93033974036 :=
  .leaf slice bounds.1

end Direct300.S7990
