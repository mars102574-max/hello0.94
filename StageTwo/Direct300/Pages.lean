import Psi094.Shard.Sheet

namespace Direct300
set_option autoImplicit false

inductive Pages : Psi094.Shard.Data → Type where
  | leaf (xs : Psi094.Shard.Data) : Pages xs
  | join {xs ys : Psi094.Shard.Data} (l : Pages xs) (r : Pages ys) : Pages (xs ++ ys)

end Direct300
