import Psi094.Shard.Sheet

namespace Direct300
set_option autoImplicit false

/-- Retain the page boundaries without changing the certified row list.
The index prevents an omitted or substituted page at a join. -/
inductive Pages : Psi094.Shard.Data → Type where
  | leaf (xs : Psi094.Shard.Data) : Pages xs
  | join {xs ys : Psi094.Shard.Data} (l : Pages xs) (r : Pages ys) : Pages (xs ++ ys)

end Direct300
