import Direct300.Schedule

namespace Direct300.S4981

def slice : Slice := ⟨17557564948, 17560928526, 57985686326, 57997330273, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 210224 := by decide +kernel

def plan : Schedule 17557564948 17560928526 57985686326 57997330273 :=
  .leaf slice bounds.1

end Direct300.S4981
