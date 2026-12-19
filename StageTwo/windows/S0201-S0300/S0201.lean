import Direct300.Schedule

namespace Direct300.S0201

def slice : Slice := ⟨827455404, 831373589, 2330448772, 2342109037, 11660265⟩

theorem bounds : slice.Valid ∧ slice.pages = 244887 := by decide +kernel

def plan : Schedule 827455404 831373589 2330448772 2342109037 :=
  .leaf slice bounds.1

end Direct300.S0201
