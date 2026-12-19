import Direct300.Schedule

namespace Direct300.S9395

def slice : Slice := ⟨32180365633, 32183638064, 109382079002, 109393722949, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 204527 := by decide +kernel

def plan : Schedule 32180365633 32183638064 109382079002 109393722949 :=
  .leaf slice bounds.1

end Direct300.S9395
