import Direct300.Schedule

namespace Direct300.S0602

def slice : Slice := ⟨2347327776, 2351030301, 7000556219, 7012188189, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 231408 := by decide +kernel

def plan : Schedule 2347327776 2351030301 7000556219 7012188189 :=
  .leaf slice bounds.1

end Direct300.S0602
