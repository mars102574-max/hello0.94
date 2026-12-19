import Direct300.Schedule

namespace Direct300.S8983

def slice : Slice := ⟨30830836856, 30834115571, 104584771845, 104596415797, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 204920 := by decide +kernel

def plan : Schedule 30830836856 30834115571 104584771845 104596415797 :=
  .leaf slice bounds.1

end Direct300.S8983
