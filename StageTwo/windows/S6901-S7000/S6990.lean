import Direct300.Schedule

namespace Direct300.S6990

def slice : Slice := ⟨24262488193, 24265802490, 81378380682, 81390024629, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207144 := by decide +kernel

def plan : Schedule 24262488193 24265802490 81378380682 81390024629 :=
  .leaf slice bounds.1

end Direct300.S6990
