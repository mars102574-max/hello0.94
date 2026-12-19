import Direct300.Schedule

namespace Direct300.S5454

def slice : Slice := ⟨19145339079, 19148689324, 63493274394, 63504918344, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209391 := by decide +kernel

def plan : Schedule 19145339079 19148689324 63493274394 63504918344 :=
  .leaf slice bounds.1

end Direct300.S5454
