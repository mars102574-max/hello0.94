import Direct300.Schedule

namespace Direct300.S8941

def slice : Slice := ⟨30693116720, 30696396093, 104095725969, 104107369921, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 204961 := by decide +kernel

def plan : Schedule 30693116720 30696396093 104095725969 104107369921 :=
  .leaf slice bounds.1

end Direct300.S8941
