import Direct300.Schedule

namespace Direct300.S8984

def slice : Slice := ⟨30834115571, 30837394269, 104596415797, 104608059744, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 204919 := by decide +kernel

def plan : Schedule 30834115571 30837394269 104596415797 104608059744 :=
  .leaf slice bounds.1

end Direct300.S8984
