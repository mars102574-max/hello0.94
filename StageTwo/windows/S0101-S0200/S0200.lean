import Direct300.Schedule

namespace Direct300.S0200

def slice : Slice := ⟨823536226, 827455404, 2318788507, 2330448772, 11660265⟩

theorem bounds : slice.Valid ∧ slice.pages = 244949 := by decide +kernel

def plan : Schedule 823536226 827455404 2318788507 2330448772 :=
  .leaf slice bounds.1

end Direct300.S0200
