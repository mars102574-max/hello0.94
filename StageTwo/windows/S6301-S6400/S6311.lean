import Direct300.Schedule

namespace Direct300.S6311

def slice : Slice := ⟨22007170244, 22010499253, 73472139035, 73483782981, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 208064 := by decide +kernel

def plan : Schedule 22007170244 22010499253 73472139035 73483782981 :=
  .leaf slice bounds.1

end Direct300.S6311
